hevc_refs_client_source := $(dir $(lastword $(MAKEFILE_LIST)))output_client.c

hevc-refs-client: $(hevc_refs_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_refs_client_source)" -o hevc-refs-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-refs-client.o $(FF_EXTRALIBS))
