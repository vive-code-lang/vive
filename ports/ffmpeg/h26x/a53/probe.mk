a53_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

a53-client: $(a53_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(a53_probe_source)" -o a53-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) a53-client.o $(FF_EXTRALIBS))
