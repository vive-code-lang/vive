vvci_probe_dir := $(dir $(lastword $(MAKEFILE_LIST)))
vvci_inputs := $(addprefix $(vvci_probe_dir),probe.c flow_probe.c dmvr_probe.c probe.h)

vvc-inter-pixels-probe: $(vvci_inputs) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$(vvci_probe_dir)probe.c" -o vvc-inter-probe.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$(vvci_probe_dir)flow_probe.c" -o vvc-inter-flow.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$(vvci_probe_dir)dmvr_probe.c" -o vvc-inter-dmvr.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-inter-probe.o vvc-inter-flow.o vvc-inter-dmvr.o $(FF_EXTRALIBS))
