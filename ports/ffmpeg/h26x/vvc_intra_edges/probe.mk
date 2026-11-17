edge_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
edge_probe_flags = $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)"

.PHONY: vvc-edge-oracle vvc-edge-candidate vvc-edge-probe
vvc-edge-oracle:
	$(CC) $(edge_probe_flags) -DVVC_EDGE_ORACLE -Dff_vvc_dsp_init=oracle_vvc_dsp_init \
	    -c "$(edge_probe_source)" -o "$(EDGE_OUT)/oracle.o"

vvc-edge-candidate:
	$(CC) $(edge_probe_flags) -c "$(edge_probe_source)" -o "$(EDGE_OUT)/candidate.o"

# Link with the stock libraries so the oracle uses the original availability
# and angle helpers even when the candidate enables the checked modes provider.
vvc-edge-probe: $(EDGE_OUT)/probe
$(EDGE_OUT)/probe: $(EDGE_OUT)/oracle.o $(EDGE_OUT)/candidate.o $(FF_DEP_LIBS)
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$(EDGE_OUT)/oracle.o" "$(EDGE_OUT)/candidate.o" $(EDGE_ARCHIVES) $(FF_EXTRALIBS))
