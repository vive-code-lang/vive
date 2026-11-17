afgs1_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

afgs1-probe: $(afgs1_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(afgs1_probe_source)" -o afgs1-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) afgs1-probe.o $(FF_EXTRALIBS))
