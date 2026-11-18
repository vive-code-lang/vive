hevc_tile_fault_source := $(dir $(lastword $(MAKEFILE_LIST)))alloc_faults.c

hevc-tile-faults: $(hevc_tile_fault_source) $(SRC_PATH)/libavcodec/hevc/ps.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(hevc_tile_fault_source)" -o hevc-tile-faults.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-tile-faults.o $(FF_EXTRALIBS))
