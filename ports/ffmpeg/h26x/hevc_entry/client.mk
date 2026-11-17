hevc_entry_client_source := $(dir $(lastword $(MAKEFILE_LIST)))picture_client.c

hevc-entry-client: $(hevc_entry_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_entry_client_source)" -o hevc-entry-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-entry-client.o $(FF_EXTRALIBS))
