vx_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

hevc-vps-ext-probe: $(vx_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(vx_probe_source)" -o hevc-vps-ext-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-vps-ext-probe.o $(FF_EXTRALIBS))
