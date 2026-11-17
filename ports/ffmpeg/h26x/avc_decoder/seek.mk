avc_decoder_dir := $(dir $(lastword $(MAKEFILE_LIST)))
avc_seek_source := $(avc_decoder_dir)seek_client.c

avc-seek-client: $(avc_seek_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(avc_seek_source)" -o avc-seek-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) avc-seek-client.o $(FF_EXTRALIBS))

avc-%-test: $(avc_decoder_dir)%_check.c $(AVC_DECODER_ARCHIVE) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) -std=c17 -O2 -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -I"$(avc_decoder_dir).." -c "$<" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) $@.o $(AVC_DECODER_ARCHIVE) $(FF_EXTRALIBS))
