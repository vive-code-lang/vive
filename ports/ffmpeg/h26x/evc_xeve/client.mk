evc_xeve_client_src := $(dir $(lastword $(MAKEFILE_LIST)))check.c

evc-xeve-client: $(evc_xeve_client_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(evc_xeve_client_src)" -o evc-xeve-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) evc-xeve-client.o $(FF_EXTRALIBS))
