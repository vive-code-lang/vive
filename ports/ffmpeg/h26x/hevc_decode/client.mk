hevc_decode_client_source := $(dir $(lastword $(MAKEFILE_LIST)))packet_client.c

hevc-decode-client: $(hevc_decode_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_decode_client_source)" -o hevc-decode-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-decode-client.o $(FF_EXTRALIBS))
