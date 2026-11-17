hevc_threads_client_source := $(dir $(lastword $(MAKEFILE_LIST)))context_client.c

hevc-threads-client: $(hevc_threads_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_threads_client_source)" -o hevc-threads-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-threads-client.o $(FF_EXTRALIBS))
