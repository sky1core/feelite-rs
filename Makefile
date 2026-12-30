.PHONY: gate source-manifest check-source-manifest extracted-models lean-proofs check-model-sources check-target verus-suite verus-core-suite kani-suite kani-core-suite spec-check unicode-check
CRATE ?= feelite-decnum
MODULE ?=
FILTER ?=
HARNESS ?=
VERUS_FUNCTION ?=
MEASURE := python3 verification/measure.py
STORE ?=
UNCHANGED = python3 -B verification/unchanged-step.py "$(STORE)"
RUST_INPUTS := core decnum Cargo.toml Cargo.lock rust-toolchain.toml verification/measure.py
VERUS_INPUTS := $(RUST_INPUTS) verification/verus-suite.sh verification/verus-core-suite.sh \
	verification/verus_check.py verification/verus-functions.tsv verification/verus-core-functions.tsv \
	verification/tool-versions.env
KANI_INPUTS := decnum/src verification/measure.py verification/kani-suite.sh verification/kani-covers.py \
	verification/tool-versions.env
KANI_CORE_INPUTS := core/src $(KANI_INPUTS) core/Cargo.toml decnum/Cargo.toml Cargo.toml Cargo.lock \
	rust-toolchain.toml verification/kani-core-suite.sh

gate: check-source-manifest
	python3 -B verification/aeneas/check-operation-chains.py
	python3 -B verification/aeneas/test-operation-chains.py
	$(MEASURE) fmt cargo fmt --all --check
	$(UNCHANGED) clippy $(RUST_INPUTS) -- $(MEASURE) clippy cargo clippy --locked --offline --all-targets -- \
		-D warnings --force-warn clippy::disallowed_methods --force-warn clippy::disallowed_macros
	$(UNCHANGED) cargo-test $(RUST_INPUTS) -- $(MEASURE) cargo-test cargo test --locked --offline
	$(MAKE) unicode-check
	$(MAKE) spec-check
	$(MEASURE) verus-check python3 verification/test_verus_check.py
	$(UNCHANGED) verus $(VERUS_INPUTS) -- $(MEASURE) verus sh verification/verus-suite.sh
	$(UNCHANGED) verus-core $(VERUS_INPUTS) -- $(MEASURE) verus-core sh verification/verus-core-suite.sh
	$(UNCHANGED) kani --reads $(KANI_INPUTS) -- $(MEASURE) kani sh verification/kani-suite.sh
	$(UNCHANGED) kani-core --reads $(KANI_CORE_INPUTS) -- $(MEASURE) kani-core sh verification/kani-core-suite.sh
	$(MAKE) check-source-manifest
	$(MAKE) check-model-sources

source-manifest:
	python3 verification/write-source-manifest.py

check-source-manifest:
	python3 verification/check-source-manifest.py

extracted-models: source-manifest
	bash verification/aeneas/regenerate-and-compare.sh . "$(OUT)" "$(STORE)" --update
	python3 verification/write-source-manifest.py

lean-proofs:
	. "$(TOOLS)/env.sh" && \
	cargo fetch --locked && \
	bash verification/aeneas/regenerate-and-compare.sh . "$(OUT)/regeneration" "$(STORE)" --update && \
	bash verification/aeneas/check-rust-boundaries.sh . "$(OUT)/boundaries" && \
	bash verification/aeneas/check-lean.sh "$$AENEAS_LEAN_BACKEND" "$(OUT)/lean" "$(STORE)" "$(JOBS)" && \
	export LEAN_PATH="$$(cd "$(OUT)/lean" && pwd):$$(cd "$$AENEAS_LEAN_BACKEND" && lake env printenv LEAN_PATH)" && \
	python3 -B verification/aeneas/test-rounded-power-stage-bound.py "$$(command -v lean)" && \
	python3 -B verification/aeneas/test-word-division-model.py "$$(command -v lean)"

check-model-sources:
	python3 verification/aeneas/model-sources.py check

check-target:
	cargo test --locked --offline -p "$(CRATE)" $(FILTER)
	@if [ -n "$(MODULE)" ]; then \
		if [ "$(CRATE)" = feelite ]; then suite=verification/verus-core-suite.sh; \
		else suite=verification/verus-suite.sh; fi; \
		$(MEASURE) verus sh $$suite "$(MODULE)" "$(VERUS_FUNCTION)"; fi
	@if [ -n "$(HARNESS)" ]; then $(MEASURE) kani sh verification/kani-suite.sh --harness "$(HARNESS)"; fi

verus-suite:
	$(MEASURE) verus-check python3 verification/test_verus_check.py
	$(MEASURE) verus sh verification/verus-suite.sh
	$(MEASURE) verus-core sh verification/verus-core-suite.sh

verus-core-suite:
	$(MEASURE) verus-core sh verification/verus-core-suite.sh

kani-suite:
	$(MEASURE) kani sh verification/kani-suite.sh
	$(MEASURE) kani-core sh verification/kani-core-suite.sh

kani-core-suite:
	$(MEASURE) kani-core sh verification/kani-core-suite.sh

spec-check:
	$(MEASURE) decimal-grids python3 verification/spec-check.py --log-constants
	$(MEASURE) specification python3 verification/spec-check.py

unicode-check:
	$(MEASURE) unicode python3 tools/unicode/generate.py --check
