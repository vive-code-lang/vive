hevc_hvcc_client_source := $(dir $(lastword $(MAKEFILE_LIST)))config_client.c

hevc-hvcc-client: $(hevc_hvcc_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_hvcc_client_source)" -o hevc-hvcc-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-hvcc-client.o $(FF_EXTRALIBS))
