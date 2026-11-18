short_parser_dir := $(dir $(lastword $(MAKEFILE_LIST)))
short_parser_source := $(short_parser_dir)client.c

short-parser-client: $(short_parser_source) $(short_parser_dir)../tests/parser_io.h $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(short_parser_source)" -o short-parser-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) short-parser-client.o $(FF_EXTRALIBS))
