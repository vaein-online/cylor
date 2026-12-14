.PHONY: help check demo conformance lean backend crypto crypto-nist model history symbolic bounds bounds-check reference clean
.PHONY: reference-build xmss-reference profile256 reference256 verify-corpus signing compact packages recovery action-index action-checkpoints
.PHONY: bench-postgres-trees bench-postgres-archives bench-postgres-loads bench-postgres-audits postgres-trees-recovery
.PHONY: bench-postgres-build bench-postgres bench-postgres-sizing bench-postgres-report bench-postgres-check
.PHONY: postgres postgres-recovery postgres-accounts postgres-witness deployment-check succession-check pilot
.PHONY: bench-tall-check bench-build bench-quick bench bench-report bench-check defaults-check bench-pauses sizing-check

.DEFAULT_GOAL := help

REF_COMMIT := 171ccbd26f098542a67eb5d2b128281c80bd71a6
REF_HARNESS := model/reference_check.c
REF_DIR    := .build/xmss-reference
REF_SRC    := params hash fips202 hash_address randombytes wots xmss xmss_core xmss_commons utils

help:
	@echo "Targets:"
	@echo "  demo       - run the Lean reference and compare one disposable restart trace with SQLite"
	@echo "  conformance - lean + crypto (including demo) + signing + packages + recovery"
	@echo "  check      - conformance + verify-corpus + compact + model + history + bounds + bench-check"
	@echo "  lean       - audit Lean proofs, traces and byte encodings (Lean 4 and Python 3)"
	@echo "  backend    - run the protected backend contract against the Lean simulation"
	@echo "  client     - run the Python v1 example, PostgreSQL 17 delivery tests and published vectors"
	@echo "  client-peer - compare a separate test program with Python v1 on a disposable service"
	@echo "  rust-client - run the standalone Rust example and v1 parity suite on PostgreSQL 17"
	@echo "  rust-offline - compare Rust and Python v1 on both published vectors with Lean"
	@echo "  rust-signing - test Rust signing and publication against the disposable service"
	@echo "  rust-readers - compare Rust and Python v1 readers on a disposable PostgreSQL 17 service"
	@echo "  postgres   - run the same contract on the signing service and a disposable PostgreSQL 17"
	@echo "               cluster, then the service as a process (PostgreSQL 17 server programs,"
	@echo "               libpq headers, pkg-config; kept out of 'check')"
	@echo "  postgres-recovery - interrupt and restore the signing service on a private PostgreSQL 17 primary"
	@echo "  postgres-trees-recovery - switch tree builders on restart and interrupt four-way builds (Linux)"
	@echo "  postgres-accounts - test peer authentication and separate accounts in rootless Podman"
	@echo "  postgres-witness - exercise the pilot recovery checklist in rootless Podman"
	@echo "  pilot      - run the document publisher, recovery and both root changes in rootless Podman"
	@echo "  deployment-check - check the pilot's restart decisions and sizing without PostgreSQL"
	@echo "  succession-check - check the pilot's trustee decisions and separate reader histories"
	@echo "  crypto     - check native Lean hashes, v3 setup, XMSS, signing, offline verification, the chain"
	@echo "               transport, history bridges, history publication and reading on real signatures,"
	@echo "               local reader restart"
	@echo "               (C compiler, OpenSSL 3 headers)"
	@echo "  crypto-nist - also run pinned NIST cases (downloads JSON on first use)"
	@echo "  model      - run the executable model: spec test vector and attack battery"
	@echo "  history    - run the history revision 2 and recovery checks"
	@echo "  symbolic   - check disclosures and history bridges with Verifpal and Python"
	@echo "               (Rust 1.98+, downloads pinned sources on first use, outside 'check')"
	@echo "  bounds     - check and print the workload counts, ideal bounds and estimates"
	@echo "  bounds-check - test the bounds calculation and its published tables"
	@echo "  reference  - fetch the RFC 8391 reference code and cross-check the model's XMSS"
	@echo "               (downloads and compiles third-party C code; needs git, gcc, libssl-dev)"
	@echo "  xmss-reference - also compare Lean XMSS with Python and the RFC reference code"
	@echo "  verify-corpus - verify the whole Python corpus in Lean, with one flipped bit in"
	@echo "               every byte of the published signature (about a minute on 20 cores)"
	@echo "  signing    - sign the published vector in Lean and compare three-level restarts,"
	@echo "               lost writes, rollovers and exhaustion with Python (about a minute on 4 cores)"
	@echo "  compact    - repeat the chain transport scenarios with the model's signer on the published"
	@echo "               root, replay a million transactions and print the observed cost"
	@echo "               (about a minute on 20 cores)"
	@echo "  action-index - compare the list and index on first uses and repeats (opt-in)"
	@echo "  action-checkpoints - compare hash and ordered sets and maps with retained roots (opt-in)"
	@echo "  packages   - also publish the public history vector in Lean, read all 28 intervals, and compare"
	@echo "               every package, commitment and skip entry with Python (about a minute on 4 cores)"
	@echo "  recovery   - kill and reopen local Lean publishers and readers, compare with SQLite,"
	@echo "               and sign through exhaustion (Linux, test stores only)"
	@echo "  profile256 - check the 256-bit candidate: byte counts, fixtures, estimates"
	@echo "               (an evaluation, kept out of 'check')"
	@echo "  reference256 - the same cross-check for the candidate's XMSS-SHA2_10_256"
	@echo "  bench-quick - sign, verify and publish with disposable keys, compare the recorded facts"
	@echo "               and show this machine's times next to the recorded ones (three minutes;"
	@echo "               Linux; kept out of 'check')"
	@echo "  bench      - the standard benchmark cases (about an hour on one core; see BENCHMARK.md)"
	@echo "  bench-postgres - measure the signing service on private PostgreSQL 17 clusters (Linux, opt-in)"
	@echo "  bench-postgres-trees - compare serial and four-way service builds (Linux, opt-in)"
	@echo "  bench-postgres-archives - compare archive audits and reader switches (Linux, opt-in)"
	@echo "  bench-postgres-loads - compare with the packed archive loader (Linux, opt-in)"
	@echo "  bench-postgres-audits - compare archive receipt with bounded and probe the stages (Linux, opt-in)"
	@echo "  bench-postgres-sizing - measure the three further defaults on PostgreSQL 17 (Linux, opt-in)"
	@echo "  bench-postgres-report - rebuild both service summaries and POSTGRES-BENCHMARK.md tables"
	@echo "  bench-postgres-check - check the recorded service cases and report without PostgreSQL"
	@echo "  bench-pauses - compare tree builds, idle preparation and disk caches (Linux, opt-in)"
	@echo "  bench-tall-check - verify the recorded tall trees and report without building trees"
	@echo "  bench-report - rebuild bench/summary.json and the tables of BENCHMARK.md from security/bench"
	@echo "  bench-check - check the fixture, tree workers, caches and recovery, then compare the"
	@echo "               summary and tables with the recorded cases (a few minutes, Linux)"
	@echo "  defaults-check - check the workload examples and tables against v3 and the benchmark summary"
	@echo "  sizing-check - check both stores against v3, history, the defaults and recorded service cases"
	@echo "  clean      - remove build output"

check: conformance verify-corpus compact model history bounds bench-check

conformance: lean crypto signing packages recovery

demo:
	cd lean/crypto && lake build cylorRef checkStore
	python3 -B -u model/test_reference.py

backend:
	cd lean && lake build BackendTests && lake env lean -DwarningAsError=true --run CheckBackend.lean

.PHONY: client client-peer client-build rust-client rust-check rust-offline rust-signing rust-readers
rust-offline:
	cd lean/crypto && lake build cylorRef
	cd client/rust && cargo test --locked --offline --test offline --test vectors -- --include-ignored --nocapture

client-build:
	cd lean/crypto && lake build cylorRef
	cd lean/postgres && lake build cylorService

client: client-build
	cd model && PYTHONPATH=../client python3 -B -u -m unittest -v test_client

PEER_TEST ?= test_client_peer
client-peer: client-build
	cd model && PYTHONPATH=../client python3 -B -u -m unittest -v $(PEER_TEST)

# Fetch both lock files on a clean checkout. The isolated Git test vendors
# the example's registry dependencies and fetches only a local snapshot.
rust-client: rust-check
rust-check: client-build
	cd client/rust && cargo fetch --locked && cargo fmt --check && \
	  cargo clippy --locked --offline --all-targets -- -D warnings && \
	  RUSTDOCFLAGS="-D warnings" cargo doc --locked --offline --no-deps && \
	  cargo test --locked --offline -- --include-ignored --nocapture && \
	  cargo test --locked --offline --release
	cd client/rust-example && cargo fetch --locked && cargo fmt --check && \
	  cargo clippy --locked --offline --all-targets -- -D warnings && \
	  RUSTDOCFLAGS="-D warnings" cargo doc --locked --offline --no-deps

# Select the host explicitly so a configured Cargo target cannot change the peer path.
rust-signing: peer_case = test_signing
rust-readers: peer_case = test_readers
rust-client: peer_tests = test_client test_client_peer test_client_example
rust-signing rust-readers: peer_tests = -k $(peer_case) test_client_peer.Comparison
rust-client rust-signing rust-readers: rust_host = $(shell rustc -vV | sed -n 's/^host: //p')
rust-signing rust-readers: client-build
rust-client rust-signing rust-readers:
	cd client/rust && cargo build --locked --offline --example client_peer --target-dir target --target $(rust_host)
	cd model && PYTHONPATH=../client CYLOR_TEST_PEER="$(CURDIR)/client/rust/target/$(rust_host)/debug/examples/client_peer" \
	  python3 -B -u -m unittest -v $(peer_tests)

postgres:
	cd lean/postgres && lake build
	cd model && python3 -B -u test_postgres.py

postgres-recovery:
	cd lean/postgres && lake build checkService
	cd model && python3 -B -u -m unittest -v test_postgres_recovery

postgres-trees-recovery:
	cd lean/postgres && lake build cylorService checkService
	cd model && python3 -B -u -m unittest -v test_postgres_trees

postgres-accounts:
	./test-postgres-accounts

postgres-witness:
	./test-postgres-accounts python3 -B -u model/postgres_drill.py

pilot:
	./test-postgres-accounts pilot

deployment-check:
	python3 -B model/test_deployment.py -v

succession-check:
	python3 -B model/test_succession.py

lean: backend defaults-check sizing-check deployment-check succession-check
	cd lean && lake build
	python3 -B test_proofs.py
	python3 -B test_allocator.py
	cd model && python3 -B test_wire.py
	cd model && python3 -B test_records.py --published
	cd model && python3 -B test_signer.py
	cd model && python3 -B test_publisher.py
	cd model && python3 -B test_reader.py

crypto:
	cd lean/crypto && lake build
	cd lean/crypto && $(CC) -I"$$(lean --print-prefix)/include" -std=c11 -Wall -Wextra -Werror \
	  -c test_digest.c -o .lake/build/test_digest.o && \
	  leanc .lake/build/test_digest.o .lake/build/lib/libcylor_digest.a -o .lake/build/test_digest && \
	  .lake/build/test_digest
	python3 -B model/test_crypto.py -v
	python3 -B model/test_xmss.py
	python3 -B model/test_setup.py -v
	python3 -B model/test_signing.py -v
	python3 -B model/test_verify.py
	python3 -B model/test_compact.py
	python3 -B model/test_actions.py
	python3 -B model/test_packages.py --bridges
	python3 -B model/test_store.py StoreTest.test_scope
	python3 -B -u model/test_reference.py

crypto-nist: crypto
	python3 -B model/test_crypto.py --nist

model:
	cd model && python3 check.py

history:
	cd model && python3 -B test_history.py

symbolic:
	cd symbolic && cargo run --locked --release --target-dir ../.build/symbolic
	python3 -B model/test_symbolic.py -v

bounds: bounds-check
	cd model && python3 -B bounds.py

bounds-check:
	cd model && python3 -B -m unittest test_bounds test_reduction

reference-build:
	mkdir -p $(REF_DIR)
	cd $(REF_DIR) && { [ -d .git ] || git init -q . ; } && \
	  { git remote get-url origin >/dev/null 2>&1 || git remote add origin https://github.com/XMSS/xmss-reference.git ; } && \
	  git fetch -q --depth 1 origin $(REF_COMMIT) && git checkout -q FETCH_HEAD
	gcc -O2 -I$(REF_DIR) -o .build/reference_check $(REF_HARNESS) \
	  $(addprefix $(REF_DIR)/,$(addsuffix .c,$(REF_SRC))) -lcrypto

reference: reference-build
	mkdir -p .build/triples
	cd model && python3 check.py --dump ../.build/triples
	.build/reference_check .build/triples 33

xmss-reference: reference
	cd lean/crypto && lake build
	python3 -B model/test_xmss.py --published .build/triples --dump .build/xmss-triples
	.build/reference_check .build/xmss-triples 8

verify-corpus:
	cd lean/crypto && lake build checkVerify
	python3 -B model/test_verify.py --full

signing:
	cd lean/crypto && lake build checkSigning
	python3 -B model/test_signing.py --full -v

compact:
	cd lean/crypto && lake build checkCompact
	python3 -B model/test_compact.py --full

action-index:
	cd lean && lake build benchActions && .lake/build/bin/benchActions

action-checkpoints:
	cd lean && lake build benchCheckpoints && .lake/build/bin/benchCheckpoints

packages:
	cd lean/crypto && lake build checkHistory
	python3 -B model/test_packages.py --full

recovery:
	cd lean/crypto && lake build checkStore
	python3 -B model/test_store.py

profile256:
	cd model && python3 -B test_profile256.py
	cd model && python3 -B compact.py
	cd model && python3 -B bounds256.py

reference256: reference-build
	mkdir -p .build/triples256
	cd model && python3 -B test_profile256.py --dump ../.build/triples256
	.build/reference_check .build/triples256 30

bench-build:
	cd lean/crypto && lake build cylorRef cylorBench

bench-quick: bench-build
	python3 -B model/bench_reference.py quick

bench: bench-build
	python3 -B model/bench_reference.py run standard

bench-postgres-build:
	cd lean/postgres && lake build cylorService
	cd lean/crypto && lake build cylorRef

bench-postgres: bench-postgres-build
	python3 -B model/bench_postgres.py standard

bench-postgres-trees:
	cd lean/postgres && lake build checkService
	cd lean/crypto && lake build cylorRef
	python3 -B model/bench_postgres_trees.py standard

bench-postgres-sizing: bench-postgres-build
	python3 -B model/bench_postgres.py sizing

bench-postgres-archives: bench-postgres-build
	python3 -B model/bench_archives.py standard

bench-postgres-loads: bench-postgres-build
	python3 -B model/bench_archives.py standard --from-packed
	python3 -B model/bench_archives.py large-0x01 --from-packed --phases

bench-postgres-audits: bench-postgres-build
	python3 -B model/bench_archives.py standard --from-78
	python3 -B model/bench_archives.py large-0x01 --from-78 --phases

bench-postgres-report:
	python3 -B model/bench_postgres_report.py

bench-postgres-check:
	python3 -B model/test_bench_postgres.py
	python3 -B model/bench_postgres_report.py --check

bench-pauses: bench-build
	cd lean/crypto && lake build benchPauses
	python3 -B model/bench_pauses.py all
	python3 -B model/bench_pauses.py collect
	python3 -B model/bench_pauses.py all --far
	python3 -B model/bench_pauses.py collect --far

bench-report:
	python3 -B model/bench_report.py

bench-tall-check: bench-build
	python3 -B model/bench_tall.py --check bench/tall
	python3 -B model/bench_report.py --check

bench-check: bench-tall-check bench-postgres-check
	cd lean/crypto && lake build benchPauses
	python3 -B model/test_pauses.py
	python3 -B model/test_bench.py

defaults-check:
	python3 -B model/test_profile_defaults.py

sizing-check:
	python3 -B model/test_size_profiles.py

clean:
	rm -rf .build lean/.lake lean/crypto/.lake lean/postgres/.lake model/__pycache__
