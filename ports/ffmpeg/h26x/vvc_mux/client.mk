vvc_mux_test_dir := $(dir $(lastword $(MAKEFILE_LIST)))
vvc_mux_client_source := $(vvc_mux_test_dir)config_client.c

vvc-mux-client: $(vvc_mux_client_source) $(vvc_mux_test_dir)../mux_probe.h $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(vvc_mux_client_source)" -o vvc-mux-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-mux-client.o $(FF_EXTRALIBS))
