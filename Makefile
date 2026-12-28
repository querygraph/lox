PLUPLU ?= ../pluplu
PINNED_FTLC := .tools/ftlc/bin/ftlc
FTLC ?= $(PINNED_FTLC)
LUX_ROOT = $(abspath $(patsubst ~/%,$(HOME)/%,$(PLUPLU)))
LUX_FTLC = $(if $(findstring /,$(FTLC)),$(abspath $(FTLC)),$(FTLC))

.PHONY: lux lux-check lux-test lux-rattle

lux:
	cargo build --locked

$(PINNED_FTLC): tools/fetch-ftlc.sh
	@mkdir -p $(@D)
	sh $< "$@"

lux-check: lux $(filter $(PINNED_FTLC),$(FTLC))
	FTLC="$(LUX_FTLC)" target/debug/lux check "$(LUX_ROOT)"

lux-test: $(filter $(PINNED_FTLC),$(FTLC))
	cargo test --locked --bin lux
	FTLC="$(LUX_FTLC)" PLUPLU="$(LUX_ROOT)" cargo test --locked --test bridge -- --ignored --test-threads=1

lux-rattle:
	cargo test --locked --test rattle -- --ignored --nocapture
