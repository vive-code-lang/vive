rtp_demux_fixture := $(dir $(lastword $(MAKEFILE_LIST)))check.c
rtp-demux-client: $(rtp_demux_fixture) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(rtp_demux_fixture)" -o rtp-demux-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) rtp-demux-client.o $(FF_EXTRALIBS))
