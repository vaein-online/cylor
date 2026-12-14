-- Pandoc filter used by build.sh.
-- In a rendered document, a relative link to a published Markdown file
-- points to its .html page; a link to any other repository file points
-- to that file on GitHub. Metadata: sourcedir (the source folder), src
-- (GitHub blob URL at the built commit), published (space-separated paths).

local dir, src, published = ".", "", {}

local function normalize(path)
  local parts = {}
  for part in path:gmatch("[^/]+") do
    if part == ".." then table.remove(parts)
    elseif part ~= "." then table.insert(parts, part) end
  end
  return table.concat(parts, "/")
end

local function Meta(meta)
  dir = pandoc.utils.stringify(meta.sourcedir or ".")
  src = pandoc.utils.stringify(meta.src or "")
  for path in pandoc.utils.stringify(meta.published or ""):gmatch("%S+") do
    published[path] = true
  end
end

local function Link(link)
  local target = link.target
  if target == "" or target:match("^#") or target:match("^%a[%w+.-]*:") then
    return nil
  end
  local path, fragment = target:match("^([^#]*)(.*)$")
  local full = normalize(dir .. "/" .. path)
  if published[full] then
    -- docs/ renders at the site root, security/ stays in its own folder.
    if dir == "docs" then
      path = full:gsub("^docs/", "")
    else
      path = path:gsub("^%.%./docs/", "../")
    end
    link.target = path:gsub("%.md$", ".html") .. fragment
  else
    link.target = src .. "/" .. full .. fragment
  end
  return link
end

return { { Meta = Meta }, { Link = Link } }
