vvc_params := ff_vvc_decode_frame_ps ff_vvc_decode_sh ff_vvc_decode_aps ff_vvc_frame_ps_free ff_vvc_ps_uninit
vvc_params_stock := $(foreach name,$(vvc_params),-D$(name)=stock_$(name))

$(PARAM_TARGET): $(PARAM_CLIENT) $(STOCK_SOURCE)/libavcodec/vvc/ps.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vvc_params_stock) -c "$(STOCK_SOURCE)/libavcodec/vvc/ps.c" -o $(PARAM_TARGET)-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(PARAM_CLIENT)" -o $(PARAM_TARGET).o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) $(PARAM_TARGET)-stock.o $(PARAM_TARGET).o $(FF_EXTRALIBS))
