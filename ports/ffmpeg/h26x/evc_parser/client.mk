evc_parser_client_src := $(dir $(lastword $(MAKEFILE_LIST)))check.c

evc-parser-client: $(evc_parser_client_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(evc_parser_client_src)" -o evc-parser-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) evc-parser-client.o $(FF_EXTRALIBS))
