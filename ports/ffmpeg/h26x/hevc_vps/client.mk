hevc_params_source := $(dir $(lastword $(MAKEFILE_LIST)))check_params.c

hevc-parameters-client: $(hevc_params_source) $(SRC_PATH)/libavcodec/hevc/ps.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(hevc_params_source)" -o hevc-parameters-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-parameters-client.o $(FF_EXTRALIBS))
