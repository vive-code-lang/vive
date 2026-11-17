rps_client_source := $(dir $(lastword $(MAKEFILE_LIST)))rps_client.c

hevc-rps-client: $(rps_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(rps_client_source)" -o hevc-rps-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-rps-client.o $(FF_EXTRALIBS))
