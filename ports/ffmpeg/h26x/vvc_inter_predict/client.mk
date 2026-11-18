vipm_probe := $(dir $(lastword $(MAKEFILE_LIST)))
# Stock and checked algorithms receive the same configured decoder objects.
vipm_stock := -Dff_vvc_predict_inter=stock_inter -Dff_vvc_predict_ciip=stock_ciip -Dff_vvc_rpr_wait_row=stock_rpr_wait_row

vvc-inter-client: $(vipm_probe)client.c $(vipm_probe)oracle.c $(SRC_PATH)/libavcodec/vvc/inter.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -include "$(SRC_PATH)/libavcodec/vvc/dec.h" -I"$(STOCK_SOURCE)" $(vipm_stock) '-DOBSERVE(n)=stock_##n' '-DVVC_INTER_SOURCE="$(STOCK_SOURCE)/libavcodec/vvc/inter.c"' -c "$(vipm_probe)oracle.c" -o vipm-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" '-DOBSERVE(n)=checked_##n' '-DVVC_INTER_SOURCE="$(SRC_PATH)/libavcodec/vvc/inter.c"' -c "$(vipm_probe)oracle.c" -o vipm-checked.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vipm-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vipm-stock.o vipm-checked.o vipm-client.o $(FF_EXTRALIBS))
