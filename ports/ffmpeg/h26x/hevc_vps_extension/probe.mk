vx_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

.PHONY: fate-vive-hevc-vps-extension
fate-vive-hevc-vps-extension: fate-hevc-alpha fate-hevc-mv-ltr fate-hevc-mv-nuh-layer-id \
                   fate-hevc-mv-position fate-hevc-mv-switch \
                   $(addprefix fate-hevc-conformance-MVHEVCS_,A B E F)

hevc-vps-ext-probe: $(vx_probe_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(vx_probe_source)" -o hevc-vps-ext-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hevc-vps-ext-probe.o $(FF_EXTRALIBS))
