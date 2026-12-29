PLUPLU ?= ../pluplu
PINNED_FTLC := .tools/ftlc/bin/ftlc
FTLC ?= $(PINNED_FTLC)
ROX ?= $(firstword $(wildcard .tools/rox/bin/rox) rox)
LOX_ROOT = $(abspath $(patsubst ~/%,$(HOME)/%,$(PLUPLU)))
LOX_FTLC = $(if $(findstring /,$(FTLC)),$(abspath $(FTLC)),$(FTLC))
LOX_ROX = $(if $(findstring /,$(ROX)),$(abspath $(ROX)),$(ROX))

.PHONY: lox lox-check lox-test lox-features lox-interop lox-prove lox-rattle lox-rox lox-den

lox:
	cargo build --locked

$(PINNED_FTLC): tools/fetch-ftlc.sh
	@mkdir -p $(@D)
	sh $< "$@"

lox-check: lox $(filter $(PINNED_FTLC),$(FTLC))
	FTLC="$(LOX_FTLC)" target/debug/lox check "$(LOX_ROOT)"

lox-test: $(filter $(PINNED_FTLC),$(FTLC))
	cargo test --locked --lib --bin lox
	FTLC="$(LOX_FTLC)" PLUPLU="$(LOX_ROOT)" cargo test --locked --test bridge -- --ignored --test-threads=1

lox-features: $(filter $(PINNED_FTLC),$(FTLC))
	cargo test --locked --bin lox closed_ -- --ignored --test-threads=1
	FTLC="$(LOX_FTLC)" cargo test --locked --bin lox random_ -- --ignored --nocapture
	FTLC="$(LOX_FTLC)" cargo test --locked --test features --test admission --test differential --test claims --test integer --test order -- --include-ignored --test-threads=1

lox-interop: $(filter $(PINNED_FTLC),$(FTLC))
	FTLC="$(LOX_FTLC)" LOX_TEST_ROX="$(LOX_ROX)" cargo test --locked --test bridge -- --ignored --test-threads=1 rox_

lox-prove:
	cargo test --locked --test rats -- --ignored --nocapture prove
	cargo test --locked --test rats -- --ignored --nocapture --test-threads=1 _laws

lox-rattle: lox-prove
	cargo test --locked --test rats -- --ignored --nocapture compatibility

lox-rox:
	ROX="$(LOX_ROX)" cargo test --locked --test rats -- --ignored --nocapture rox

lox-den:
	cargo test --locked --test rats -- --ignored --nocapture den_script
