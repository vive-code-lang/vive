vdm_probe := $(dir $(lastword $(MAKEFILE_LIST)))
vdm_stock := -Dff_vvc_predict_inter=vdm_stock_inter -Dff_vvc_predict_ciip=vdm_stock_ciip

vvc-dmvr-client: $(vdm_probe)client.c $(vdm_probe)oracle.c $(SRC_PATH)/libavcodec/vvc/inter.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vdm_stock) '-DOBSERVE(n)=vdm_stock_##n' '-DVVC_INTER_SOURCE="$(STOCK_SOURCE)/libavcodec/vvc/inter.c"' -c "$(vdm_probe)oracle.c" -o vdm-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" '-DOBSERVE(n)=vdm_checked_##n' '-DVVC_INTER_SOURCE="$(SRC_PATH)/libavcodec/vvc/inter.c"' -c "$(vdm_probe)oracle.c" -o vdm-checked.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vdm-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vdm-stock.o vdm-checked.o vdm-client.o $(FF_EXTRALIBS))
