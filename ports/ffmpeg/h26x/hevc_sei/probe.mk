hevc_sei_client_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

hevc-sei-client: $(hevc_sei_client_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hevc_sei_client_source)" -o hevc-sei-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-sei-client.o $(FF_EXTRALIBS))
