evc_demux_client_src := $(dir $(lastword $(MAKEFILE_LIST)))check.c

evc-demux-client: $(evc_demux_client_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(evc_demux_client_src)" -o evc-demux-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) evc-demux-client.o $(FF_EXTRALIBS))
