evc_mux_client_src := $(dir $(lastword $(MAKEFILE_LIST)))check.c

evc-mux-client: $(evc_mux_client_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(evc_mux_client_src)" -o evc-mux-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) evc-mux-client.o $(FF_EXTRALIBS))
