.PHONY: gate check-source-manifest check-target verus-suite kani-suite spec-check unicode-check
CRATE ?= feelite-decnum
MODULE ?=
FILTER ?=
HARNESS ?=
VERUS_FUNCTION ?=
MEASURE := python3 verification/measure.py

gate: check-source-manifest
	$(MEASURE) fmt cargo fmt --all --check
	$(MEASURE) clippy cargo clippy --locked --offline --all-targets -- -D warnings \
		--force-warn clippy::disallowed_methods --force-warn clippy::disallowed_macros
	$(MEASURE) cargo-test cargo test --locked --offline
	$(MAKE) unicode-check
	$(MAKE) spec-check
	$(MEASURE) verus sh verification/verus-suite.sh
	$(MEASURE) kani sh verification/kani-suite.sh
	$(MAKE) check-source-manifest

check-source-manifest:
	python3 verification/check-source-manifest.py

check-target:
	cargo test --locked --offline -p "$(CRATE)" $(FILTER)
	@if [ -n "$(MODULE)" ]; then $(MEASURE) verus sh verification/verus-suite.sh "$(MODULE)" "$(VERUS_FUNCTION)"; fi
	@if [ -n "$(HARNESS)" ]; then $(MEASURE) kani sh verification/kani-suite.sh --harness "$(HARNESS)"; fi

verus-suite:
	$(MEASURE) verus sh verification/verus-suite.sh

kani-suite:
	$(MEASURE) kani sh verification/kani-suite.sh

spec-check:
	$(MEASURE) decimal-grids python3 verification/spec-check.py --log-constants
	$(MEASURE) specification python3 verification/spec-check.py

unicode-check:
	$(MEASURE) unicode python3 tools/unicode/generate.py --check
