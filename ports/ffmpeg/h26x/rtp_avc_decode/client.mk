avc_rtp_probe := $(dir $(lastword $(MAKEFILE_LIST)))packet_client.c
avc-rtp-client: $(avc_rtp_probe) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(avc_rtp_probe)" -o avc-rtp-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) avc-rtp-client.o $(FF_EXTRALIBS))
