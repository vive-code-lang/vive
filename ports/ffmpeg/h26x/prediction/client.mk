codec_prediction_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c

codec-prediction-client: $(codec_prediction_client) $(FF_DEP_LIBS) $(STOCK_SOURCE)/libavcodec/h264pred.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(STOCK_SOURCE)" -DHAVE_AV_CONFIG_H -Dff_h264_pred_init=stock_h264_pred_init -c "$(STOCK_SOURCE)/libavcodec/h264pred.c" -o codec-prediction-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o codec-prediction-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) codec-prediction-stock.o codec-prediction-client.o $(FF_EXTRALIBS))
