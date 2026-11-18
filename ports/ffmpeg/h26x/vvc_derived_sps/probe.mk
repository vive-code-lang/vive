vss_probe := $(dir $(lastword $(MAKEFILE_LIST)))
vss_names := ff_vvc_decode_frame_ps ff_vvc_decode_aps ff_vvc_decode_sh ff_vvc_frame_ps_free ff_vvc_ps_uninit
vss_original := $(foreach f,$(vss_names),-D$(f)=pinned_$(f))

vvc-derived-sps-probe: $(vss_probe)probe.c $(vss_probe)oracle.c $(STOCK_SOURCE)/libavcodec/vvc/ps.c $(SRC_PATH)/libavcodec/vvc/ps.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vss_original) -DVSS_ENTRY=old_sps '-DVSS_SOURCE="$(STOCK_SOURCE)/libavcodec/vvc/ps.c"' -c "$(vss_probe)oracle.c" -o vss-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -DVSS_ENTRY=active_sps '-DVSS_SOURCE="$(SRC_PATH)/libavcodec/vvc/ps.c"' -c "$(vss_probe)oracle.c" -o vss-active.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vss-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vss-stock.o vss-active.o vss-probe.o $(FF_EXTRALIBS))
