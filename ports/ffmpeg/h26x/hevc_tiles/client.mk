geometry_source := $(dir $(lastword $(MAKEFILE_LIST)))geometry_client.c

hevc-geometry-client: $(geometry_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(geometry_source)" -o hevc-geometry-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-geometry-client.o $(FF_EXTRALIBS))
