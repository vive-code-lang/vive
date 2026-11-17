h274_hash_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

h274-hash-probe: $(h274_hash_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(h274_hash_probe_source)" -o h274-hash-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) h274-hash-probe.o $(FF_EXTRALIBS))
