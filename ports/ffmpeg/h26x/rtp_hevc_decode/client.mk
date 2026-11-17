rtp_hevc_client_source := $(dir $(lastword $(MAKEFILE_LIST)))client.c

rtp-hevc-client: $(rtp_hevc_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(rtp_hevc_client_source)" -o rtp-hevc-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) rtp-hevc-client.o $(FF_EXTRALIBS))
