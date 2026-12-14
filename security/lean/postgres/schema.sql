-- Protected state of the Lean signer, for PostgreSQL 17.
--
-- Run once per database, as the role that will own the schema. The login
-- role of the service must exist and gets only what the service needs:
--
--   psql -v ON_ERROR_STOP=1 -v signer=cylor_signer -f schema.sql
--
-- The service decides every transition and checks it before it commits.
-- The triggers below repeat the rules that never bend, so that a wrong
-- write fails in the database too.

BEGIN;

CREATE SCHEMA cylor;
REVOKE ALL ON SCHEMA cylor FROM PUBLIC;

-- An exact natural number of any size. NaN and infinity are excluded.
CREATE DOMAIN cylor.nat AS numeric
  CHECK (VALUE >= 0 AND VALUE < 'Infinity'::numeric AND scale(VALUE) = 0);

CREATE TABLE cylor.meta (
  only_row        boolean PRIMARY KEY DEFAULT true CHECK (only_row),
  schema_version  integer NOT NULL
);
INSERT INTO cylor.meta (schema_version) VALUES (1);

-- One row per root. `version` counts every committed change of the root's
-- state, in whatever table. `service` names the signer directory that
-- holds the seed. `credential` is the digest of the owner's current token.
CREATE TABLE cylor.root (
  root_id     bytea PRIMARY KEY CHECK (octet_length(root_id) = 64),
  public_key  bytea NOT NULL,
  profile     integer NOT NULL CHECK (profile BETWEEN 0 AND 255),
  revision    integer NOT NULL CHECK (revision = 2),
  service     bytea NOT NULL CHECK (octet_length(service) = 64),
  principal   cylor.nat NOT NULL,
  generation  cylor.nat NOT NULL,
  credential  bytea NOT NULL CHECK (octet_length(credential) = 64),
  version     cylor.nat NOT NULL,
  retired     boolean NOT NULL DEFAULT false
);

-- The active slots. Level 0 is the root slot. A deeper level holds the
-- certificate that opens its slot, signed at position next_position - 1
-- of the level above.
CREATE TABLE cylor.branch (
  root_id        bytea NOT NULL REFERENCES cylor.root,
  level          integer NOT NULL CHECK (level >= 0),
  next_position  integer NOT NULL CHECK (next_position >= 0),
  certificate    bytea,
  PRIMARY KEY (root_id, level),
  CHECK ((level = 0) = (certificate IS NULL))
);

-- Application contexts can be long, so they get a surrogate key. The index
-- makes one row per exact context: equal digests of different contexts
-- would refuse the second one.
CREATE TABLE cylor.application (
  app_id   bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
  root_id  bytea NOT NULL REFERENCES cylor.root,
  app      bytea NOT NULL,
  count    cylor.nat NOT NULL DEFAULT 0,
  head     bytea CHECK (octet_length(head) = 64),
  CHECK ((count = 0) = (head IS NULL))
);
CREATE UNIQUE INDEX application_exact ON cylor.application (root_id, sha256(app));

-- One row per committed record. `k` is U384, 48 bytes big-endian.
CREATE TABLE cylor.publication (
  app_id      bigint NOT NULL REFERENCES cylor.application,
  k           bytea NOT NULL CHECK (octet_length(k) = 48),
  before      bytea NOT NULL CHECK (octet_length(before) = 64),
  commitment  bytea NOT NULL CHECK (octet_length(commitment) = 64),
  package     bytea NOT NULL,
  skip        bytea NOT NULL,
  PRIMARY KEY (app_id, k)
);

-- One version covers a reader's whole checkpoint and its evidence.
-- `credential` is the digest of the token that the reader's requests carry.
-- `records`, `gaps` and `conflicts` count the rows that the reader keeps in
-- the three tables below, so that a lost row shows when they are read.
CREATE TABLE cylor.reader (
  root_id       bytea NOT NULL REFERENCES cylor.root,
  reader_id     cylor.nat NOT NULL,
  app           bytea NOT NULL,
  revision      integer NOT NULL CHECK (revision = 2),
  archive       boolean NOT NULL,
  credential    bytea NOT NULL CHECK (octet_length(credential) = 64),
  version       cylor.nat NOT NULL,
  count         cylor.nat NOT NULL,
  commitment    bytea NOT NULL CHECK (octet_length(commitment) = 64),
  last_ordinal  cylor.nat,
  adopted       cylor.nat,
  records       cylor.nat NOT NULL DEFAULT 0,
  gaps          cylor.nat NOT NULL DEFAULT 0,
  conflicts     cylor.nat NOT NULL DEFAULT 0,
  PRIMARY KEY (root_id, reader_id)
);

-- `seq` is the reader version that added the row.
CREATE TABLE cylor.reader_record (
  root_id     bytea NOT NULL,
  reader_id   cylor.nat NOT NULL,
  seq         cylor.nat NOT NULL,
  k           cylor.nat NOT NULL,
  ordinal     cylor.nat NOT NULL,
  commitment  bytea NOT NULL CHECK (octet_length(commitment) = 64),
  document    bytea NOT NULL,
  package     bytea NOT NULL,
  PRIMARY KEY (root_id, reader_id, seq),
  FOREIGN KEY (root_id, reader_id) REFERENCES cylor.reader
);

-- The skipped half-open range [first_index, end_index).
CREATE TABLE cylor.reader_gap (
  root_id      bytea NOT NULL,
  reader_id    cylor.nat NOT NULL,
  seq          cylor.nat NOT NULL,
  first_index  cylor.nat NOT NULL,
  end_index    cylor.nat NOT NULL,
  PRIMARY KEY (root_id, reader_id, seq),
  FOREIGN KEY (root_id, reader_id) REFERENCES cylor.reader
);

-- Both signed records of a conflict, and the bridge when one explains it.
CREATE TABLE cylor.reader_conflict (
  root_id            bytea NOT NULL,
  reader_id          cylor.nat NOT NULL,
  seq                cylor.nat NOT NULL,
  first_k            cylor.nat NOT NULL,
  first_ordinal      cylor.nat NOT NULL,
  first_commitment   bytea NOT NULL,
  first_document     bytea NOT NULL,
  first_package      bytea NOT NULL,
  second_k           cylor.nat NOT NULL,
  second_ordinal     cylor.nat NOT NULL,
  second_commitment  bytea NOT NULL,
  second_document    bytea NOT NULL,
  second_package     bytea NOT NULL,
  bridge             bytea,
  PRIMARY KEY (root_id, reader_id, seq),
  FOREIGN KEY (root_id, reader_id) REFERENCES cylor.reader
);

-- A root keeps its identity, moves forward one version at a time and
-- changes nothing once it is retired.
CREATE FUNCTION cylor.root_guard() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  IF TG_OP = 'DELETE' THEN
    RAISE EXCEPTION 'cylor: a root is never deleted';
  END IF;
  IF OLD.retired THEN
    RAISE EXCEPTION 'cylor: the root is retired';
  END IF;
  IF NEW.root_id <> OLD.root_id OR NEW.public_key <> OLD.public_key
     OR NEW.profile <> OLD.profile OR NEW.revision <> OLD.revision
     OR NEW.service <> OLD.service THEN
    RAISE EXCEPTION 'cylor: the identity of a root never changes';
  END IF;
  IF NEW.version <> OLD.version + 1 THEN
    RAISE EXCEPTION 'cylor: every change advances the state version by one';
  END IF;
  IF NEW.generation <> OLD.generation AND NEW.generation <> OLD.generation + 1 THEN
    RAISE EXCEPTION 'cylor: the owner generation advances by one';
  END IF;
  IF NEW.generation = OLD.generation
     AND (NEW.principal <> OLD.principal OR NEW.credential <> OLD.credential) THEN
    RAISE EXCEPTION 'cylor: the owner changes only with its generation';
  END IF;
  RETURN NEW;
END $$;

CREATE TRIGGER root_guard BEFORE UPDATE OR DELETE ON cylor.root
  FOR EACH ROW EXECUTE FUNCTION cylor.root_guard();

-- A slot starts at position zero under a spent parent position, advances
-- by one and keeps its certificate.
CREATE FUNCTION cylor.branch_guard() RETURNS trigger LANGUAGE plpgsql AS $$
DECLARE
  target bytea;
BEGIN
  IF TG_OP = 'DELETE' THEN
    target := OLD.root_id;
  ELSE
    target := NEW.root_id;
  END IF;
  IF EXISTS (SELECT 1 FROM cylor.root r WHERE r.root_id = target AND r.retired) THEN
    RAISE EXCEPTION 'cylor: the root is retired';
  END IF;
  IF TG_OP = 'DELETE' THEN
    IF OLD.level = 0 THEN
      RAISE EXCEPTION 'cylor: the root slot is never removed';
    END IF;
    RETURN OLD;
  END IF;
  IF TG_OP = 'UPDATE' THEN
    IF NEW.root_id <> OLD.root_id OR NEW.level <> OLD.level
       OR NEW.certificate IS DISTINCT FROM OLD.certificate
       OR NEW.next_position <> OLD.next_position + 1 THEN
      RAISE EXCEPTION 'cylor: a slot only advances by one position';
    END IF;
    RETURN NEW;
  END IF;
  IF NEW.next_position <> 0 THEN
    RAISE EXCEPTION 'cylor: a new slot starts at position zero';
  END IF;
  IF NEW.level > 0 AND NOT EXISTS (
       SELECT 1 FROM cylor.branch b
       WHERE b.root_id = NEW.root_id AND b.level = NEW.level - 1 AND b.next_position > 0) THEN
    RAISE EXCEPTION 'cylor: a child slot needs a spent parent position';
  END IF;
  RETURN NEW;
END $$;

CREATE TRIGGER branch_guard BEFORE INSERT OR UPDATE OR DELETE ON cylor.branch
  FOR EACH ROW EXECUTE FUNCTION cylor.branch_guard();

-- No row of a retired root changes: applications, readers and what the
-- readers keep. Root, branch and publication check it in their own guards.
-- Triggers of one table fire in the order of their names, so `alive`
-- speaks before the other guards.
CREATE FUNCTION cylor.alive() RETURNS trigger LANGUAGE plpgsql AS $$
DECLARE
  target bytea;
BEGIN
  IF TG_OP = 'DELETE' THEN
    target := OLD.root_id;
  ELSE
    target := NEW.root_id;
  END IF;
  IF EXISTS (SELECT 1 FROM cylor.root r WHERE r.root_id = target AND r.retired) THEN
    RAISE EXCEPTION 'cylor: the root is retired';
  END IF;
  IF TG_OP = 'DELETE' THEN
    RETURN OLD;
  END IF;
  RETURN NEW;
END $$;

CREATE TRIGGER alive BEFORE INSERT OR UPDATE OR DELETE ON cylor.application
  FOR EACH ROW EXECUTE FUNCTION cylor.alive();
CREATE TRIGGER alive BEFORE INSERT OR UPDATE OR DELETE ON cylor.reader
  FOR EACH ROW EXECUTE FUNCTION cylor.alive();
CREATE TRIGGER alive BEFORE INSERT OR UPDATE OR DELETE ON cylor.reader_record
  FOR EACH ROW EXECUTE FUNCTION cylor.alive();
CREATE TRIGGER alive BEFORE INSERT OR UPDATE OR DELETE ON cylor.reader_gap
  FOR EACH ROW EXECUTE FUNCTION cylor.alive();
CREATE TRIGGER alive BEFORE INSERT OR UPDATE OR DELETE ON cylor.reader_conflict
  FOR EACH ROW EXECUTE FUNCTION cylor.alive();

-- An application only grows by one record at a time.
CREATE FUNCTION cylor.application_guard() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  IF TG_OP = 'DELETE' THEN
    RAISE EXCEPTION 'cylor: an application is never deleted';
  END IF;
  IF NEW.app_id <> OLD.app_id OR NEW.root_id <> OLD.root_id OR NEW.app <> OLD.app
     OR NEW.count <> OLD.count + 1 OR NEW.head IS NULL THEN
    RAISE EXCEPTION 'cylor: an application grows by one record';
  END IF;
  RETURN NEW;
END $$;

CREATE TRIGGER application_guard BEFORE UPDATE OR DELETE ON cylor.application
  FOR EACH ROW EXECUTE FUNCTION cylor.application_guard();

-- A record follows the head of its application, under a live root.
CREATE FUNCTION cylor.publication_guard() RETURNS trigger LANGUAGE plpgsql AS $$
DECLARE
  current_head bytea;
  is_retired boolean;
BEGIN
  SELECT a.head, r.retired INTO current_head, is_retired
    FROM cylor.application a JOIN cylor.root r ON r.root_id = a.root_id
    WHERE a.app_id = NEW.app_id;
  IF NOT FOUND OR is_retired THEN
    RAISE EXCEPTION 'cylor: no live root for this record';
  END IF;
  IF current_head IS NOT NULL AND current_head <> NEW.before THEN
    RAISE EXCEPTION 'cylor: a record follows the head of its application';
  END IF;
  RETURN NEW;
END $$;

CREATE TRIGGER publication_guard BEFORE INSERT ON cylor.publication
  FOR EACH ROW EXECUTE FUNCTION cylor.publication_guard();

CREATE FUNCTION cylor.append_only() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  RAISE EXCEPTION 'cylor: % is append-only', TG_TABLE_NAME;
END $$;

CREATE TRIGGER publication_rows BEFORE UPDATE OR DELETE ON cylor.publication
  FOR EACH ROW EXECUTE FUNCTION cylor.append_only();
CREATE TRIGGER publication_table BEFORE TRUNCATE ON cylor.publication
  FOR EACH STATEMENT EXECUTE FUNCTION cylor.append_only();
CREATE TRIGGER gap_rows BEFORE UPDATE OR DELETE ON cylor.reader_gap
  FOR EACH ROW EXECUTE FUNCTION cylor.append_only();
CREATE TRIGGER conflict_rows BEFORE UPDATE OR DELETE ON cylor.reader_conflict
  FOR EACH ROW EXECUTE FUNCTION cylor.append_only();

-- A reader keeps its pins and moves forward one version at a time. Its
-- count and its numbers of gaps and conflicts never go back, and it adopts
-- only with its first record. Its token is replaced on its own and leaves
-- the checkpoint as it is.
CREATE FUNCTION cylor.reader_guard() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  IF TG_OP = 'DELETE' THEN
    RAISE EXCEPTION 'cylor: a reader is never deleted';
  END IF;
  IF NEW.root_id <> OLD.root_id OR NEW.reader_id <> OLD.reader_id OR NEW.app <> OLD.app
     OR NEW.revision <> OLD.revision OR NEW.archive <> OLD.archive THEN
    RAISE EXCEPTION 'cylor: the pins of a reader never change';
  END IF;
  IF NEW.credential <> OLD.credential THEN
    IF NEW.version <> OLD.version OR NEW.count <> OLD.count
       OR NEW.commitment <> OLD.commitment
       OR NEW.last_ordinal IS DISTINCT FROM OLD.last_ordinal
       OR NEW.adopted IS DISTINCT FROM OLD.adopted
       OR NEW.records <> OLD.records OR NEW.gaps <> OLD.gaps
       OR NEW.conflicts <> OLD.conflicts THEN
      RAISE EXCEPTION 'cylor: a reader token changes on its own';
    END IF;
  ELSIF NEW.version <> OLD.version + 1 THEN
    RAISE EXCEPTION 'cylor: every change advances the reader version by one';
  ELSIF NEW.count < OLD.count OR NEW.gaps < OLD.gaps OR NEW.conflicts < OLD.conflicts THEN
    RAISE EXCEPTION 'cylor: a reader never goes back';
  ELSIF NEW.adopted IS DISTINCT FROM OLD.adopted
        AND (OLD.adopted IS NOT NULL OR OLD.count <> 0 OR NEW.adopted = 0
             OR NEW.count <> NEW.adopted + 1 OR NEW.records <> 1) THEN
    RAISE EXCEPTION 'cylor: a reader adopts only with its first record';
  END IF;
  RETURN NEW;
END $$;

CREATE TRIGGER reader_guard BEFORE UPDATE OR DELETE ON cylor.reader
  FOR EACH ROW EXECUTE FUNCTION cylor.reader_guard();

-- The service reads everything and changes only what a transition needs.
GRANT USAGE ON SCHEMA cylor TO :"signer";
GRANT SELECT ON ALL TABLES IN SCHEMA cylor TO :"signer";
GRANT INSERT, UPDATE ON cylor.root, cylor.application, cylor.reader TO :"signer";
GRANT INSERT, UPDATE, DELETE ON cylor.branch TO :"signer";
GRANT INSERT ON cylor.publication, cylor.reader_gap, cylor.reader_conflict TO :"signer";
GRANT INSERT, DELETE ON cylor.reader_record TO :"signer";

COMMIT;
