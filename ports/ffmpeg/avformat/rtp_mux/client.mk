rtp_mux_fixture := $(dir $(lastword $(MAKEFILE_LIST)))check.c
rtp-mux-client: $(rtp_mux_fixture) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(rtp_mux_fixture)" -o rtp-mux-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) rtp-mux-client.o $(FF_EXTRALIBS))
