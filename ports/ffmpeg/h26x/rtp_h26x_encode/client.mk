rtp_h26x_client_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c

rtp-h26x-client: $(rtp_h26x_client_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(rtp_h26x_client_src)" -o rtp-h26x-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) rtp-h26x-client.o $(FF_EXTRALIBS))
