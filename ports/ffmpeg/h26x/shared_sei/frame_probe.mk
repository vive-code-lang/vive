shared_sei_frame_source := $(dir $(lastword $(MAKEFILE_LIST)))frame_probe.c

shared-sei-frame-client: $(shared_sei_frame_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(shared_sei_frame_source)" -o shared-sei-frame-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) shared-sei-frame-client.o $(FF_EXTRALIBS))
