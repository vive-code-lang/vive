hevc_parser_client_source := $(dir $(lastword $(MAKEFILE_LIST)))api_client.c

hevc-parser-client: $(hevc_parser_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_parser_client_source)" -o hevc-parser-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-parser-client.o $(FF_EXTRALIBS))
