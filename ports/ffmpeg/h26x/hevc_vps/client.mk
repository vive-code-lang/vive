hevc_params_source := $(dir $(lastword $(MAKEFILE_LIST)))check_params.c

hevc-parameters-unchecked-client: hevc_reader_mode := -DUNCHECKED_BITSTREAM_READER=1
hevc-parameters-client hevc-parameters-unchecked-client: $(hevc_params_source) $(SRC_PATH)/libavcodec/hevc/ps.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(hevc_reader_mode) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(hevc_params_source)" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" $(FF_EXTRALIBS))
