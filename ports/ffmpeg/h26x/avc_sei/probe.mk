avc_sei_client := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

avc-sei-client: $(avc_sei_client) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(avc_sei_client)" -o avc-sei-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) avc-sei-client.o $(FF_EXTRALIBS))
