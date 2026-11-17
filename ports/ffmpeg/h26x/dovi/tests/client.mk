dovi_client_source := $(dir $(lastword $(MAKEFILE_LIST)))packet_client.c

dovi-packet-client: $(dovi_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(dovi_client_source)" -o dovi-packet-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) dovi-packet-client.o $(FF_EXTRALIBS))
