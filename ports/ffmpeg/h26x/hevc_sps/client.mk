sps_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

hevc-sps-probe-unchecked: CPPFLAGS += -DUNCHECKED_BITSTREAM_READER=1
hevc-sps-probe hevc-sps-probe-unchecked: $(sps_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(sps_probe_source)" -o $@.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) $@.o $(FF_EXTRALIBS))
