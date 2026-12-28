PLUPLU ?= ../pluplu
PINNED_FTLC := .tools/ftlc/bin/ftlc
FTLC ?= $(PINNED_FTLC)
ROX ?= $(firstword $(wildcard .tools/rox/bin/rox) rox)
LUX_ROOT = $(abspath $(patsubst ~/%,$(HOME)/%,$(PLUPLU)))
LUX_FTLC = $(if $(findstring /,$(FTLC)),$(abspath $(FTLC)),$(FTLC))
LUX_ROX = $(if $(findstring /,$(ROX)),$(abspath $(ROX)),$(ROX))

.PHONY: lux lux-check lux-test lux-interop lux-prove lux-rattle lux-rox lux-den

lux:
	cargo build --locked

$(PINNED_FTLC): tools/fetch-ftlc.sh
	@mkdir -p $(@D)
	sh $< "$@"

lux-check: lux $(filter $(PINNED_FTLC),$(FTLC))
	FTLC="$(LUX_FTLC)" target/debug/lux check "$(LUX_ROOT)"

lux-test: $(filter $(PINNED_FTLC),$(FTLC))
	cargo test --locked --lib --bin lux
	FTLC="$(LUX_FTLC)" PLUPLU="$(LUX_ROOT)" cargo test --locked --test bridge -- --ignored --test-threads=1

lux-interop: $(filter $(PINNED_FTLC),$(FTLC))
	FTLC="$(LUX_FTLC)" LUX_TEST_ROX="$(LUX_ROX)" cargo test --locked --test bridge -- --ignored --exact rox_editor_verifies_the_current_buffer_and_recovers_after_repair

lux-prove:
	cargo test --locked --test rats -- --ignored --nocapture prove

lux-rattle: lux-prove
	cargo test --locked --test rats -- --ignored --nocapture compatibility

lux-rox:
	ROX="$(LUX_ROX)" cargo test --locked --test rats -- --ignored --nocapture rox

lux-den:
	cargo test --locked --test rats -- --ignored --nocapture den_script
