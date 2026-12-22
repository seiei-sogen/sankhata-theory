{
  # Agda と cubical ライブラリの版を、nixpkgs のリリース (リビジョン 1e69be93f906) で固定する。
  inputs.nixpkgs.url = "https://releases.nixos.org/nixpkgs/nixpkgs-27.05pre1144026.1e69be93f906/nixexprs.tar.zst";

  outputs =
    { nixpkgs, ... }:
    {
      packages = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ] (
        system: {
          default = nixpkgs.legacyPackages.${system}.agda.withPackages (p: [ p.cubical ]);
        }
      );
    };
}
