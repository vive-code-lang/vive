// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
const vscode = require("vscode");

let client;

async function activate(context) {
  const config = vscode.workspace.getConfiguration("vive.languageServer");
  const command = config.get("path");
  if (!command) return;
  const { LanguageClient } = require("vscode-languageclient/node");
  const watcher = vscode.workspace.createFileSystemWatcher("**/*.vive");
  context.subscriptions.push(watcher);
  client = new LanguageClient("vive", "Vive", { command, args: config.get("arguments") }, {
    documentSelector: [{ scheme: "file", language: "vive" }],
    synchronize: { fileEvents: watcher },
  });
  await client.start();
}

function deactivate() {
  return client?.stop();
}

module.exports = { activate, deactivate };
