hevc_mux_test_dir := $(dir $(lastword $(MAKEFILE_LIST)))
hevc_mux_client_source := $(hevc_mux_test_dir)config_client.c

hevc-mux-client: $(hevc_mux_client_source) $(hevc_mux_test_dir)../mux_probe.h $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_mux_client_source)" -o hevc-mux-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-mux-client.o $(FF_EXTRALIBS))
