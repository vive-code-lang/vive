.PHONY: vvc-ctu-trace-object
vvc-ctu-trace-object:
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec/vvc" -I"$(VCI_HEADERS)" -c "$(VCI_SOURCE)" -o "$(VCI_OBJECT)"
