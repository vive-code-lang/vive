amr_client_source := $(dir $(lastword $(MAKEFILE_LIST)))parser_client.c

amr-parser-client: $(amr_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(amr_client_source)" -o amr-parser-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) amr-parser-client.o $(FF_EXTRALIBS))
