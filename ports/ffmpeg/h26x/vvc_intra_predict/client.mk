vvc_predict_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vvc-predict-client: $(vvc_predict_client) $(STOCK_SOURCE)/libavcodec/vvc/dsp.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" -Dff_vvc_dsp_init=stock_vvc_dsp_init -c "$(STOCK_SOURCE)/libavcodec/vvc/dsp.c" -o vvc-predict-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-predict-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-predict-stock.o vvc-predict-client.o $(FF_EXTRALIBS))
