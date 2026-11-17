hdr_vivid_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

hdr-vivid-probe: $(hdr_vivid_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hdr_vivid_probe_source)" -o hdr-vivid-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hdr-vivid-probe.o $(FF_EXTRALIBS))
