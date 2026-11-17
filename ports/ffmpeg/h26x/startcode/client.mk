video_startcode_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c

video-startcode-client: $(video_startcode_client) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o video-startcode-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) video-startcode-client.o $(FF_EXTRALIBS))
