dovi_ts_client_source := $(dir $(lastword $(MAKEFILE_LIST)))client.c

dovi-ts-client: $(dovi_ts_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(dovi_ts_client_source)" -o dovi-ts-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) dovi-ts-client.o $(FF_EXTRALIBS))
