raw_probe_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c

raw-probe-client: $(raw_probe_client) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o raw-probe-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) raw-probe-client.o $(FF_EXTRALIBS))
