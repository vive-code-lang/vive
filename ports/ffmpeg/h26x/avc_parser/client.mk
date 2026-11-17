avc_parser_client := $(dir $(lastword $(MAKEFILE_LIST)))parser_client.c

avc-parser-client: $(avc_parser_client) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(avc_parser_client)" -o avc-parser-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) avc-parser-client.o $(FF_EXTRALIBS))
