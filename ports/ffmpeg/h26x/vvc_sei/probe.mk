vvc_sei_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

vvc-sei-probe: $(vvc_sei_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(vvc_sei_probe_source)" -o vvc-sei-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-sei-probe.o $(FF_EXTRALIBS))
