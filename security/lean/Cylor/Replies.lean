/- Replies shared by the pure publication machine and its host. -/
import Cylor.Encoding

namespace Cylor.Host

/-- Storage's answer to one write. -/
inductive Ack where
  /-- The new branch is durable. -/
  | acknowledged
  /-- The old or the new branch is durable. The caller cannot tell which. -/
  | uncertain
  /-- Another generation owns the root. Nothing was written. -/
  | fenced
  deriving DecidableEq, Repr

inductive Reply where
  | signature (bytes : Bytes)
  /-- Every position is spent. Nothing was signed. -/
  | exhausted
  /-- The request is not one this signer accepts. -/
  | refused
  /-- Persistence is uncertain. The session is closed. -/
  | storageError
  /-- Another owner took the root. The session is closed. -/
  | lostOwnership
  /-- The session closed earlier, or another request is running. -/
  | closed
  /-- An internal check failed. The session is closed. -/
  | failed (reason : String)
  deriving DecidableEq, Repr

/-- The signer can accept another request after these replies. -/
def Reply.clean : Reply → Bool
  | .signature _ | .exhausted | .refused => true
  | _ => false

inductive Published where
  /-- `U384(k) || C[k] || sig[k]`, committed before it is returned. -/
  | package (bytes : Bytes)
  /-- The index is committed to another document. -/
  | conflict
  /-- Not the next index of the application, or a field is too long. -/
  | refused
  /-- Every position is spent. Nothing was signed. -/
  | exhausted
  /-- Persistence is uncertain. The publisher is closed. -/
  | storageError
  /-- Another owner took the root. The publisher is closed. -/
  | lostOwnership
  /-- The publisher closed earlier, or another request is running. -/
  | closed
  /-- An internal check failed. The publisher is closed. -/
  | failed (reason : String)
  deriving DecidableEq, Repr

/-- The replies after which the publisher takes another request. -/
def Published.clean : Published → Bool
  | .package _ | .conflict | .refused | .exhausted => true
  | _ => false

inductive Recovered where
  /-- The committed package and skip entry of the record. -/
  | row (package skip : Bytes)
  | missing
  /-- The publisher is closed, or another request is running. -/
  | closed
  deriving DecidableEq, Repr

end Cylor.Host
