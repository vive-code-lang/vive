pps_probe := $(dir $(lastword $(MAKEFILE_LIST)))
pps_public := ff_vvc_decode_frame_ps ff_vvc_decode_sh ff_vvc_decode_aps ff_vvc_frame_ps_free ff_vvc_ps_uninit
pps_stock := $(foreach name,$(pps_public),-D$(name)=pps_stock_$(name))

vvc-derived-pps-client: $(pps_probe)client.c $(pps_probe)oracle.c $(SRC_PATH)/libavcodec/vvc/ps.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(pps_stock) -DPPS_DECODE=stock_decode_pps '-DPPS_SOURCE="$(STOCK_SOURCE)/libavcodec/vvc/ps.c"' -c "$(pps_probe)oracle.c" -o pps-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -DPPS_DECODE=checked_decode_pps '-DPPS_SOURCE="$(SRC_PATH)/libavcodec/vvc/ps.c"' -c "$(pps_probe)oracle.c" -o pps-checked.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o pps-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) pps-stock.o pps-checked.o pps-client.o $(FF_EXTRALIBS))
